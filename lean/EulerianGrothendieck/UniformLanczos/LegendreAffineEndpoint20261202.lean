import UniformLanczos.LegendreUnitEndpoint20261202

noncomputable section
open Polynomial MeasureTheory
open UniformLanczos.LegendreUnitEndpoint20261202
namespace UniformLanczos.LegendreAffineEndpoint20261202

def affine (s x : ℝ) : ℝ[X] := C s+C (x-s)*X

theorem affine_degree (s x : ℝ) : (affine s x).natDegree ≤ 1 := by
  unfold affine
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

theorem affine_square_integral (p : ℝ[X]) {s x : ℝ} (hs : s<x) :
    (∫ y in (0:ℝ)..1,((p.comp (affine s x)).eval y)^2) =
      (x-s)⁻¹*(∫ y in s..x,(p.eval y)^2) := by
  simp only [Polynomial.eval_comp,affine,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  have h := intervalIntegral.integral_comp_add_mul (f := fun y : ℝ => (p.eval y)^2)
    (a := (0:ℝ)) (b := 1) (sub_ne_zero.mpr hs.ne') s
  simpa [smul_eq_mul] using h

theorem polynomial_endpoint (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n)
    {s x : ℝ} (hs : s<x) :
    (p.eval x)^2 ≤ ((n:ℝ)+1)^2/(x-s) * ∫ y in s..x,(p.eval y)^2 := by
  have hd : (p.comp (affine s x)).natDegree≤n :=
    Polynomial.natDegree_comp_le.trans (by
      calc
        p.natDegree*(affine s x).natDegree ≤ n*1 := Nat.mul_le_mul hp (affine_degree s x)
        _ = n := mul_one _)
  have h := unit_interval_endpoint (p.comp (affine s x)) n hd
  rw [affine_square_integral p hs,Polynomial.eval_comp] at h
  have he : (affine s x).eval 1=x := by simp [affine]; ring
  rw [he] at h
  simpa [div_eq_mul_inv,mul_assoc] using h

end UniformLanczos.LegendreAffineEndpoint20261202
#print axioms UniformLanczos.LegendreAffineEndpoint20261202.affine_degree
#print axioms UniformLanczos.LegendreAffineEndpoint20261202.affine_square_integral
#print axioms UniformLanczos.LegendreAffineEndpoint20261202.polynomial_endpoint
