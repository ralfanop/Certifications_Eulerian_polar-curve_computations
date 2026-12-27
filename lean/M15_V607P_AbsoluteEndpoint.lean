import M15_V607P_AbsoluteRadialAccuracy
import M15_V607M_ConnectorMomentum

/-! Explicit mixed truncation of the actual outgoing endpoint. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

def absoluteSheetEndpoint {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ)
    {y : ℝ} (hy : phase k n y=1) (x : ℝ) (N L : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (N+1), absoluteRadialApprox hk hn c hy x (L+1) i 1 *
    (((scaledGenerator k hk.le n).distance x:ℂ)^2)⁻¹^i

theorem absoluteSheetEndpoint_accuracy {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) (N L : ℕ) :
    ∃ E H : ℝ, 0≤E ∧ 0≤H ∧ ∀ᶠ x : ℝ in atTop,
      ∀ ray : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), ray.R<x →
      let d := (scaledGenerator k hk.le n).distance x
      ‖ray.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) x-
        absoluteSheetEndpoint hk hn c hy x N L‖ ≤
        E*(1/d^2)^(N+1)+H/(Real.log d)^(L+1) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨T,C,hT,hC,E,hE,hRay⟩ := fixed_ray_radial_coefficients hk hn c y
  obtain ⟨H,hH,hRad⟩ := absoluteRadialApprox_accuracy hk hn c hy L
  refine ⟨E N,∑ i ∈ Finset.range (N+1), H i,hE N,Finset.sum_nonneg (fun i _ => hH i),?_⟩
  filter_upwards [eventually_ge_atTop T,hRad,eventually_gt_atTop (0:ℝ),
    (real_distance_atTop hk n).eventually (eventually_ge_atTop (1:ℝ)),
    (log_distance_tendsto hk n).eventually (eventually_ge_atTop (1:ℝ))] with x hxT hrad hx hd hell
  intro ray hr
  dsimp only
  let d := g.distance x
  have hd1 : 1≤d := hd
  have hlog : 0<Real.log d := zero_lt_one.trans_le hell
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ray.radialProfileTruncation x N x) _).trans ?_
  refine add_le_add (hRay x hxT ray hr N x le_rfl).2 ?_
  unfold RayData.radialProfileTruncation absoluteSheetEndpoint
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul,norm_mul,ray.sheetRescaledRadial_center hx hr.le,norm_pow,norm_inv,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hd1)]
  have hpow : (d^2)⁻¹^i≤1 := pow_le_one₀ (by positivity) ((inv_le_one₀ (by positivity : 0<d^2)).2 (one_le_pow₀ hd1))
  exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans (hrad ray hr i 1 le_rfl)

end M15.Normalized.ComplexGeometry
