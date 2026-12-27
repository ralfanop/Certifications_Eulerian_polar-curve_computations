import M15_V607N_AbsoluteEndpoint

/-! The sector-weighted canonical coefficient array of each genuine principal radial
sector is inserted into the actual outgoing Riccati solution. Independent
radial and logarithmic cutoffs retain a mixed remainder. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

theorem absolutePrincipalEndpoint_weighted_accuracy {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (N L : ℕ) :
    ∃ E : ℝ, 0≤E ∧ ∀ᶠ x : ℝ in atTop, ∀ d : RayData k n c 0
      (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R<x →
      ‖d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) x-
        absoluteJostEndpoint hk hn c x N L‖≤
        E*(1/(scaledGenerator k hk.le n).distance x^2)^(N+1)+
          ∑ j ∈ Finset.range (N+1), (1/(scaledGenerator k hk.le n).distance x^2)^j/(Real.log ((scaledGenerator k hk.le n).distance x))^L := by
  let g := scaledGenerator k hk.le n
  obtain ⟨T,C,hT,hC,E,hE,hRay⟩ := fixed_ray_radial_coefficients hk hn c 0
  refine ⟨E N,hE N,?_⟩
  have hh := finite_eventually_uniform (Finset.range (N+1))
    (fun j ell => ‖principalRadialSector hk n c j 1 ell-
        logLayerSum (absolutePrincipalRadialPolynomial hk hn c j (s:=1) le_rfl) L ell‖≤1/ell^L)
    (fun j _ => absolutePrincipalSector_tail hk hn c j L le_rfl)
  filter_upwards [(log_distance_tendsto hk n).eventually hh,eventually_ge_atTop T,
    (real_distance_atTop hk n).eventually (eventually_ge_atTop (Real.exp 1))] with x h hx hd
  intro d hdx
  let D := g.distance x
  let ell := Real.log D
  have hx0 := hT.trans_le hx
  have hd0 : 0<D := hx0.trans_le (g.distance_ge hx0.le)
  have hd1 : 1≤D := (Real.one_le_exp_iff.mpr (by norm_num)).trans hd
  have he : 1≤ell := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hd
  have he0 := zero_lt_one.trans_le he
  let z : ℂ := ((D:ℂ)^2)⁻¹
  have hz : ‖z‖=1/D^2 := by
    dsimp only [z]
    rw [norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hd0.le,one_div]
  have hz1 : ‖z‖≤1 := by rw [hz]; exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hfinite : ‖d.radialProfileTruncation x N x-absoluteJostEndpoint hk hn c x N L‖≤
      ∑ j ∈ Finset.range (N+1), (1/D^2)^j/ell^L := by
    unfold radialProfileTruncation absoluteJostEndpoint
    dsimp only
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    change ‖d.radialProfileCoefficient x j x*z^j-
      logLayerSum (absolutePrincipalRadialPolynomial hk hn c j (s:=1) le_rfl) L ell*z^j‖≤_
    rw [← sub_mul,norm_mul,norm_pow,d.rescaledRadialCoefficient_center (hk:=hk) hx0 hdx.le,
      principalSector_rescaled_eq d hx0 j le_rfl]
    rw [hz]
    exact (mul_le_mul_of_nonneg_right (h j hj) (pow_nonneg (by positivity : 0≤1/D^2) _)).trans_eq (by ring)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hRay x hx d hdx N x le_rfl).2 hfinite)

end M15.Normalized.ComplexGeometry
