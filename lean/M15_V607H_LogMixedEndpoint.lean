import M15_V607H_LogRadialPolynomials
import M15_V607G_MixedEndpoint

/-! The all-order log polynomials approximate the genuine scaled outgoing
Riccati endpoint simultaneously with any independent radial cutoff. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

def logPolynomialEndpoint (p : FormalMultilinearSeries ℝ LogTriple ℂ) (g : Generator)
    (x : ℝ) (N L : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (N+1), (fixedLogRadialPolynomial p L (Real.log (Real.log (g.distance x))) j 1).eval
    ((Real.log (g.distance x):ℂ)⁻¹)*(((g.distance x:ℂ)^2)⁻¹)^j

theorem actual_log_polynomial_endpoint_mixed {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) (movingPotentialLogGerm k n c z)) ∧
      ∀ L : ℕ, ∃ T : ℝ, 1≤T ∧ ∃ E H : ℕ→ℝ, (∀ j, 0≤E j) ∧ (∀ j, 0≤H j) ∧
        ∀ x ≥ T, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R<x →
          ∀ N : ℕ, ‖d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) x-
            logPolynomialEndpoint p (scaledGenerator k hk.le n) x N L‖ ≤
          E N*(1/(scaledGenerator k hk.le n).distance x^2)^(N+1)+
          ∑ j ∈ Finset.range (N+1), H j*(Real.log (Real.log ((scaledGenerator k hk.le n).distance x))/
            Real.log ((scaledGenerator k hk.le n).distance x))^L*(1/(scaledGenerator k hk.le n).distance x^2)^j := by
  let g := scaledGenerator k hk.le n
  obtain ⟨p,hp,h⟩ := actual_log_radial_polynomial hk hn c
  obtain ⟨S,C,hS,hC,E,hE,h'⟩ := fixed_ray_radial_coefficients hk hn c 0
  refine ⟨p,hp,fun L => ?_⟩
  obtain ⟨T,hT,H,hH,hL⟩ := h L
  refine ⟨max T S,hT.trans (le_max_left _ _),E,H,hE,hH,fun x hx d hd N => ?_⟩
  have hxT := (le_max_left T S).trans hx
  have hxS := (le_max_right T S).trans hx
  have hx0 := zero_lt_one.trans_le (hT.trans hxT)
  have hpD : 0<g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  let z : ℂ := ((g.distance x:ℂ)^2)⁻¹
  have hz : ‖z‖=1/g.distance x^2 := by
    rw [show z=((g.distance x:ℂ)^2)⁻¹ from rfl,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hpD.le,one_div]
  have hfinite : ‖d.radialProfileTruncation x N x-logPolynomialEndpoint p g x N L‖ ≤
      ∑ j ∈ Finset.range (N+1), H j*(Real.log (Real.log (g.distance x))/Real.log (g.distance x))^L*(1/g.distance x^2)^j := by
    unfold radialProfileTruncation logPolynomialEndpoint
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    change ‖d.radialProfileCoefficient x j x*z^j-
      (fixedLogRadialPolynomial p L (Real.log (Real.log (g.distance x))) j 1).eval
        ((Real.log (g.distance x):ℂ)⁻¹)*z^j‖ ≤ _
    rw [← sub_mul,norm_mul,norm_pow,hz,d.rescaledRadialCoefficient_center (hk:=hk) hx0 hd.le j]
    exact mul_le_mul_of_nonneg_right (hL x hxT d hd.le j 1 le_rfl) (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h' x hxS d hd N x le_rfl).2 hfinite)

end M15.Normalized.ComplexGeometry
