import M15_V607F_ActualRadialCoefficients

noncomputable section
set_option maxHeartbeats 400000
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraRemainder

/-- The polynomial with stabilized, recursively integrated coefficients has
a genuinely higher radial remainder, even after every prescribed finite
hierarchy of iterated-log normalizers. -/
theorem fixed_ray_radial_coefficient_mixed {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) (ps : List ℕ) (N : ℕ) (m : ℝ) (hN : m < 2*((N:ℝ)+1))
    (d : ∀ ell : ℝ, RayData k n c y
      (I/(((scaledGenerator k hk.le n).distance ((scaledGenerator k hk.le n).U (Real.exp ell))):ℂ)))
    (h : ∀ᶠ ell : ℝ in atTop, (d ell).R < (scaledGenerator k hk.le n).U (Real.exp ell)) :
    Tendsto (fun ell : ℝ =>
      let g := scaledGenerator k hk.le n
      let x := g.U (Real.exp ell)
      Real.exp (m*ell)*logarithmicWeight ps ell*
        ‖(d ell).scaledRiccati (rayScale g x) x-(d ell).radialProfileTruncation x N x‖)
        atTop (𝓝 0) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨T,C,_,_,E,hE,hm⟩ := fixed_ray_radial_coefficients hk hn c y
  have hU : Tendsto (fun ell : ℝ => g.U (Real.exp ell)) atTop atTop :=
    g.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  change Tendsto (fun ell : ℝ => Real.exp (m*ell)*logarithmicWeight ps ell*
    ‖(d ell).scaledRiccati (rayScale g (g.U (Real.exp ell))) (g.U (Real.exp ell))-
      (d ell).radialProfileTruncation (g.U (Real.exp ell)) N (g.U (Real.exp ell))‖)
      atTop (𝓝 0)
  apply mixed_error_of_radial_bound ps _ (C:=E N) (hE N) hN
  filter_upwards [h,hU.eventually (eventually_ge_atTop T)] with ell hd hx
  rw [abs_of_nonneg (norm_nonneg _)]
  refine ((hm (g.U (Real.exp ell)) hx (d ell) hd N (g.U (Real.exp ell)) le_rfl).2).trans_eq ?_
  rw [g.distance_U,← Real.exp_nat_mul]
  norm_num
  have he : (Real.exp (2*ell)^(N+1))⁻¹ = Real.exp (-(2*((N:ℝ)+1)*ell)) := by
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    push_cast
    ring
  simp only [he, true_or]

end M15.Normalized.ComplexGeometry
