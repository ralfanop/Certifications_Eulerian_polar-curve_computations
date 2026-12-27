import M15_V607G_IndependentRadial
import M15_V607G_GlobalMatching

/-! Joint radial and inverse-generator approximation at the physical
matching point, with a frequency-free coefficient family. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

def independentEndpoint (a : ℕ → ℂ) (g : Generator) (x : ℝ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (N+1), (a 0+a 1*(x:ℂ)⁻¹)^(j+1)*universalRadialCoefficient j 1*
    (((g.distance x:ℂ)^2)⁻¹)^j

theorem actual_independent_endpoint_mixed {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∃ T : ℝ, 1 ≤ T ∧ ∃ E H : ℕ → ℝ, (∀ j, 0 ≤ E j) ∧ (∀ j, 0 ≤ H j) ∧
        ∀ x ≥ T, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R < x →
          ∀ N : ℕ, ‖d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) x-
            independentEndpoint a (scaledGenerator k hk.le n) x N‖ ≤
            E N*(1/(scaledGenerator k hk.le n).distance x^2)^(N+1)+
              ∑ j ∈ Finset.range (N+1), (H j/x^2)*(1/(scaledGenerator k hk.le n).distance x^2)^j := by
  let g := scaledGenerator k hk.le n
  obtain ⟨a,ha,T,hT,H,hH,h⟩ := actual_independent_radial_endpoint hk hn c
  obtain ⟨S,C,hS,hC,E,hE,h'⟩ := fixed_ray_radial_coefficients hk hn c 0
  refine ⟨a,ha,max T S,hT.trans (le_max_left _ _),E,H,hE,hH,fun x hx d hd N => ?_⟩
  have hxT := (le_max_left T S).trans hx
  have hxS := (le_max_right T S).trans hx
  have hx0 := zero_lt_one.trans_le (hT.trans hxT)
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  let z : ℂ := ((g.distance x:ℂ)^2)⁻¹
  have hz : ‖z‖=1/g.distance x^2 := by
    rw [show z=((g.distance x:ℂ)^2)⁻¹ from rfl,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,one_div]
  have hfinite : ‖d.radialProfileTruncation x N x-independentEndpoint a g x N‖ ≤
      ∑ j ∈ Finset.range (N+1), (H j/x^2)*(1/g.distance x^2)^j := by
    unfold radialProfileTruncation independentEndpoint
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    change ‖d.radialProfileCoefficient x j x*z^j-
      (a 0+a 1*(x:ℂ)⁻¹)^(j+1)*universalRadialCoefficient j 1*z^j‖ ≤ _
    rw [← sub_mul,norm_mul,norm_pow,hz]
    exact mul_le_mul_of_nonneg_right (h x hxT d hd.le j) (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h' x hxS d hd N x le_rfl).2 hfinite)

/-- At the matching point the logarithmic momentum is obtained by
multiplying the scaled Riccati approximation error by D(x)^(-3). -/
theorem RayData.endpoint_logMomentum_error {k : ℝ} {n : ℕ} {c : ℂ} {x : ℝ} (hk : 0 < k)
    (d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)))
    (hx : 0 < x) (hf : d.normalizedJost x ≠ 0) (b : ℂ) :
    ‖d.spatialMomentum x/d.jost x-(I*(I/((scaledGenerator k hk.le n).distance x:ℂ))-
      b/((scaledGenerator k hk.le n).distance x:ℂ)^3)‖ =
      ‖d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) x-b‖/
        (scaledGenerator k hk.le n).distance x^3 := by
  let g := scaledGenerator k hk.le n
  have hp : 0 < g.distance x := hx.trans_le (g.distance_ge hx.le)
  have hc : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [d.logarithmicMomentum_eq hf,scaledRiccati,rayScale_eq _ le_rfl]
  change ‖I*(I/(g.distance x:ℂ))-d.riccati x-(I*(I/(g.distance x:ℂ))-b/(g.distance x:ℂ)^3)‖ =
    ‖(g.distance x:ℂ)^3*d.riccati x-b‖/g.distance x^3
  rw [show I*(I/(g.distance x:ℂ))-d.riccati x-(I*(I/(g.distance x:ℂ))-b/(g.distance x:ℂ)^3) =
    -(((g.distance x:ℂ)^3*d.riccati x-b)/(g.distance x:ℂ)^3) by field_simp [hc] <;> ring,
    norm_neg,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]

end M15.Normalized.ComplexGeometry
