import M15_V607F_ActualMixedCoefficients

noncomputable section
set_option maxHeartbeats 600000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry.RayData
open M15.VolterraCoefficients
variable {k : ℝ} {n : ℕ} {c q : ℂ} (d : RayData k n c 0 q)

def mixedProfileTruncation (a : ℕ → ℂ) (x : ℝ) (N L : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (N+1), (d.mixedProfilePolynomial a x L j t).eval ((x:ℂ)⁻¹)*
    (((scaledGenerator k d.hk.le n).distance x:ℂ)^2)⁻¹^j

theorem mixedProfileTruncation_double_sum (a : ℕ → ℂ) (x : ℝ) (N L : ℕ) (t : ℝ) :
    d.mixedProfileTruncation a x N L t =
      ∑ j ∈ Finset.range (N+1), (∑ i ∈ Finset.range ((j+1)*L+1),
        (d.mixedProfilePolynomial a x L j t).coeff i * (x:ℂ)⁻¹^i)*
        (((scaledGenerator k d.hk.le n).distance x:ℂ)^2)⁻¹^j := by
  simp only [mixedProfileTruncation,mixedProfilePolynomial_eval_sum]

theorem mixedProfileTruncation_error (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x)
    (N L : ℕ) (t : ℝ) (H : ℕ → ℝ)
    (h : ∀ j ≤ N, ‖d.radialProfileCoefficient x j t-(d.mixedProfilePolynomial a x L j t).eval ((x:ℂ)⁻¹)‖ ≤ H j/x^(L+1)) :
    ‖d.radialProfileTruncation x N t-d.mixedProfileTruncation a x N L t‖ ≤
      (∑ j ∈ Finset.range (N+1), H j*(1/(scaledGenerator k d.hk.le n).distance x^2)^j)/x^(L+1) := by
  let g := scaledGenerator k d.hk.le n
  let z : ℂ := ((g.distance x:ℂ)^2)⁻¹
  have hp : 0 < g.distance x := hx.trans_le (g.distance_ge hx.le)
  have hz : ‖z‖=1/g.distance x^2 := by
    rw [show z=((g.distance x:ℂ)^2)⁻¹ from rfl,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,one_div]
  unfold radialProfileTruncation mixedProfileTruncation
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change ‖d.radialProfileCoefficient x j t*z^j-(d.mixedProfilePolynomial a x L j t).eval ((x:ℂ)⁻¹)*z^j‖ ≤
    H j*(1/g.distance x^2)^j*(x^(L+1))⁻¹
  rw [← sub_mul,norm_mul,norm_pow,hz]
  exact (mul_le_mul_of_nonneg_right (h j hj') (by positivity)).trans_eq (by ring)

end M15.Normalized.ComplexGeometry.RayData
