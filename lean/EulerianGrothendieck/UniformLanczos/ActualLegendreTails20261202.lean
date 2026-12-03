import UniformLanczos.LegendreAffineEndpoint20261202
import UniformLanczos.ActualUniformJacobiWindow20261202
import UniformLanczos.ActualJacobiBandwidth20261202

noncomputable section
open Polynomial Set MeasureTheory
open UniformLanczos.LegendreAffineEndpoint20261202
open UniformLanczos.ActualJacobiBandwidth20261202
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualLegendreEndpoint20261202
open UniformLanczos.Lemma513SupportUniform
namespace UniformLanczos.ActualLegendreTails20261202

theorem actual_endpoint (M : ℕ) (hM : 4≤M) (k : ℕ) {s x : ℝ} (hs : s<x) :
    actualPoly M hM k x^2 ≤ ((k:ℝ)+1)^2/(x-s) *
      ∫ y in s..x,actualPoly M hM k y^2 :=
  polynomial_endpoint (normalized M hM k) k (normalized_degree_bound M hM k) hs

theorem actual_reflected_endpoint (M : ℕ) (hM : 4≤M) (k : ℕ) {s x : ℝ} (hs : s<x) :
    actualPoly M hM k (-x)^2 ≤ ((k:ℝ)+1)^2/(x-s) *
      ∫ y in s..x,actualPoly M hM k (-y)^2 := by
  simp_rw [actual_square_even]
  exact actual_endpoint M hM k hs

/-- The weighted second tail for the literal adjacent polynomials,
without the four endpoint inequality hypotheses. -/
theorem actual_weighted_tail (M k : ℕ) (hM : 4≤M) {s r c : ℝ}
    (hs : 0<s) (hsr : s<r) (hr : r<1/2) (hscale : 1≤(M:ℝ)*(r-s))
    (hFirst : tailMass M (actualPoly M hM k) s ≤ Real.exp (-c*(M:ℝ)))
    (hPrev : tailMass M (actualPoly M hM (k-1)) s ≤ Real.exp (-c*(M:ℝ))) :
    weightedTail M (actualPoly M hM k) (actualPoly M hM (k-1)) r ≤
      2*((k:ℝ)+1)^2*Real.exp (-c*(M:ℝ)) := by
  have hc : ((((k-1:ℕ):ℝ)+1)^2)≤((k:ℝ)+1)^2 := by
    have h : ((k-1:ℕ):ℝ)≤(k:ℝ) := by exact_mod_cast Nat.sub_le k 1
    gcongr
  apply global_weighted_tail M k hM _ _ hs hsr hr hscale
    (actualPoly_continuous M hM k) (actualPoly_continuous M hM (k-1)) ?_ ?_ ?_ ?_ hFirst hPrev
  · intro x hx
    exact actual_endpoint M hM k (hsr.trans_le hx.1)
  · intro x hx
    have h := hsr.trans_le hx.1
    exact (actual_endpoint M hM (k-1) h).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sub_nonneg.mpr h.le))
        (intervalIntegral.integral_nonneg h.le (fun y _ => sq_nonneg _)))
  · intro x hx
    exact actual_reflected_endpoint M hM k (hsr.trans_le hx.1)
  · intro x hx
    have h := hsr.trans_le hx.1
    exact (actual_reflected_endpoint M hM (k-1) h).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sub_nonneg.mpr h.le))
        (intervalIntegral.integral_nonneg h.le (fun y _ => sq_nonneg _)))

end UniformLanczos.ActualLegendreTails20261202
#print axioms UniformLanczos.ActualLegendreTails20261202.actual_endpoint
#print axioms UniformLanczos.ActualLegendreTails20261202.actual_reflected_endpoint
#print axioms UniformLanczos.ActualLegendreTails20261202.actual_weighted_tail
