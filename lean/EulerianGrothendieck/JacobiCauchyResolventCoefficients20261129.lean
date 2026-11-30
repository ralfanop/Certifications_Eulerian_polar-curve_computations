import EulerianGrothendieck.JacobiPropagation20261127
import EulerianGrothendieck.RecurrenceAllOrder20261127
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory NormedSpace Finset
namespace M12CauchyResolventCoefficients
open M12BilateralJacobi M12JacobiPropagation

/-- The perturbation identity is obtained from two actual inverse equations. -/
theorem resolvent_perturbation (J V R0 R1 : Op) (z e : ℂ)
    (h0 : R0*(z • (1:Op)-J)=1)
    (h1 : (z • (1:Op)-(J+e • V))*R1=1) :
    R1 = R0+(e • (R0*V))*R1 := by
  have h : (z • (1:Op)-J)*R1 = 1+(e • V)*R1 := by
    calc
      _ = ((z • (1:Op)-(J+e • V)) + e • V)*R1 := by congr 1; abel
      _ = _ := by rw [add_mul,h1]
  calc
    R1 = (R0*(z • (1:Op)-J))*R1 := by rw [h0,one_mul]
    _ = R0*((z • (1:Op)-J)*R1) := by rw [mul_assoc]
    _ = _ := by
      rw [h,mul_add,mul_one]
      simp only [smul_mul_assoc,mul_smul_comm,mul_assoc]

theorem resolvent_entry_expansion (J V R0 R1 : Op) (z e : ℂ)
    (h0 : R0*(z • (1:Op)-J)=1)
    (h1 : (z • (1:Op)-(J+e • V))*R1=1)
    (N : ℕ) (k l : ℤ) :
    entry R1 k l =
      (∑ n ∈ range N, e^n*entry ((R0*V)^n*R0) k l) +
        e^N*entry ((R0*V)^N*R1) k l := by
  have h := M12RecurrenceAllOrder.iterated_resolvent R0 (e • (R0*V)) R1
    (resolvent_perturbation J V R0 R1 z e h0 h1) N
  have he := congrArg (entryMap k l) h
  simpa only [map_add,map_sum,smul_pow,smul_mul_assoc,map_smul,entryMap_apply,smul_eq_mul] using he

/-- Angularly parametrized Cauchy contour weight, including the
normalization and the actual contour derivative. -/
def contourWeight (f : ℂ → ℂ) (z dz : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1/(2*(Real.pi:ℂ)*Complex.I))*f (z t)*dz t

def coefficient (w : ℝ → ℂ) (R0 V : ℝ → Op) (n : ℕ) (k l : ℤ) : ℂ :=
  ∫ t in (0:ℝ)..1, w t*entry (((R0 t*V t)^n)*R0 t) k l

/-- Exact entrywise Cauchy integral expansion of every finite order,
with the full last resolvent factor kept in the remainder. -/
theorem actual_cauchy_expansion (J : Op) (V R0 R1 : ℝ → Op)
    (z w : ℝ → ℂ) (e : ℂ) (N : ℕ) (k l : ℤ)
    (hV : Continuous V) (h0c : Continuous R0) (h1c : Continuous R1) (hw : Continuous w)
    (h0 : ∀ t, R0 t*(z t • (1:Op)-J)=1)
    (h1 : ∀ t, (z t • (1:Op)-(J+e • V t))*R1 t=1) :
    (∫ t in (0:ℝ)..1, w t*entry (R1 t) k l) =
      (∑ n ∈ range N, e^n*coefficient w R0 V n k l) +
      e^N*(∫ t in (0:ℝ)..1, w t*entry ((R0 t*V t)^N*R1 t) k l) := by
  let A : ℕ → ℝ → ℂ := fun n t => w t*entry ((R0 t*V t)^n*R0 t) k l
  let E : ℝ → ℂ := fun t => w t*entry ((R0 t*V t)^N*R1 t) k l
  have hA (n : ℕ) : Continuous (A n) := hw.mul
    ((entryMap k l).continuous.comp (((h0c.mul hV).pow n).mul h0c))
  have hE : Continuous E := hw.mul
    ((entryMap k l).continuous.comp (((h0c.mul hV).pow N).mul h1c))
  have hsum : IntervalIntegrable (fun t => ∑ n ∈ range N, e^n*A n t)
      volume 0 1 := by
    have he : (fun t : ℝ => ∑ n ∈ range N, e^n*A n t) =
        ∑ n ∈ range N, (fun t : ℝ => e^n*A n t) := by
      funext t
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := 1)
      (range N) (f := fun n t => e^n*A n t)
      (fun n _ => (continuous_const.mul (hA n)).intervalIntegrable (μ := volume) 0 1)
  calc
    _ = ∫ t in (0:ℝ)..1, (∑ n ∈ range N, e^n*A n t)+e^N*E t := by
      apply intervalIntegral.integral_congr
      intro t _
      change w t*entry (R1 t) k l = (∑ n ∈ range N, e^n*A n t)+e^N*E t
      rw [resolvent_entry_expansion J (V t) (R0 t) (R1 t) (z t) e (h0 t) (h1 t) N k l,
        mul_add,Finset.mul_sum]
      simp only [A,E,mul_left_comm]
    _ = (∫ t in (0:ℝ)..1, ∑ n ∈ range N, e^n*A n t) +
        (∫ t in (0:ℝ)..1, e^N*E t) :=
      intervalIntegral.integral_add hsum ((continuous_const.mul hE).intervalIntegrable 0 1)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (s := range N) (f := fun n t => e^n*A n t)
        (fun n _ => (continuous_const.mul (hA n)).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul]
      simp_rw [intervalIntegral.integral_const_mul]
      rfl

/-- A uniform entrywise remainder bound on the parametrized contour
transfers with the same order and constant to its Cauchy integral. -/
theorem cauchy_remainder_bound (E : ℝ → ℂ) (e : ℂ) (N : ℕ) (D : ℝ)
    (hD : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖E t‖ ≤ D) :
    ‖e^N*(∫ t in (0:ℝ)..1, E t)‖ ≤ ‖e‖^N*D := by
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := D) (f := E) hD

end M12CauchyResolventCoefficients
#print axioms M12CauchyResolventCoefficients.resolvent_perturbation
#print axioms M12CauchyResolventCoefficients.resolvent_entry_expansion
#print axioms M12CauchyResolventCoefficients.actual_cauchy_expansion
#print axioms M12CauchyResolventCoefficients.cauchy_remainder_bound
